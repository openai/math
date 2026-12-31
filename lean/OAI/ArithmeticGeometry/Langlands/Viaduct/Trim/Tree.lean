module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Trim.Descent
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Descending tensor flags

Write an arbitrary parenthesized tensor by a tree, with labels (repetition
allowed) furnishing objects, intervals and flag data for its leaves.
Use a leaf labelled by the tensor unit, full interval and trivial flag to
represent an empty product.
`Descender.gain_tree`: descendant flags still yield the score increase
on the tensor product.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Trim

open NumberTheory.Langlands

open scoped Ac
open _root_.Topology Filter

variable {W : Ac.{0}} [Tensor W] {B H : WireSys W} {i : B.Emb H}
variable {I J : Type} {X : I → W} {Y : J → W}

inductive Tree (I : Type)
  | leaf (a : I)
  | pair (l r : Tree I)

namespace Tree

def total (d : I → ℝ) : Tree I → ℝ
  | leaf a => d a
  | pair l r => l.total d + r.total d

def wire (X : I → W) : Tree I → W
  | leaf a => X a
  | pair l r => l.wire X ⊗ₒ r.wire X

variable [B.Independent] [H.Independent]

def cell (p : ∀ a, Span B (X a)) : (t : Tree I) → Span B (t.wire X)
  | leaf a => p a
  | pair l r => (l.cell p).cell (r.cell p)

def pairOp (p : ∀ a, Span B (X a)) (l r : Tree I) :
    IndepPair (l.cell p).Cut (r.cell p).Cut ((pair l r).cell p).Cut :=
  (l.cell p).pair (r.cell p)

variable (p : ∀ a, Span B (X a))

/-- Tensor of the cuts. -/
def rect (u : ∀ a, (p a).Cut) : (t : Tree I) → (t.cell p).Cut
  | leaf a => u a
  | pair l r => (pairOp p l r).rect (l.rect u) (r.rect u)

/-- Kernel of passing to the tensor of quotients. -/
def mask (u : ∀ a, (p a).Cut) : (t : Tree I) → (t.cell p).Cut
  | leaf a => u a
  | pair l r => (pairOp p l r).left (l.mask u) ⊔ (pairOp p l r).right (r.mask u)

theorem aligns {p} {p' : ∀ a, Span H (X a)}
    (hp : ∀ a, Align i (p a) (p' a)) (t : Tree I) :
    Align i (t.cell p) (t.cell p') := by
  induction t with
  | leaf a => exact hp a
  | pair _ _ l r => exact l.cell r

variable [B.Complete]

/-- Additive tensor of flags. -/
def tensor (F : ∀ a, Score (p a).Cut) : (t : Tree I) → Score (t.cell p).Cut
  | leaf a => F a
  | pair l r => (pairOp p l r).tensor (l.tensor F) (r.tensor F)

theorem bounded {F : ∀ a, Score (p a).Cut} (h : ∀ a, (F a).Bounded) (t : Tree I) :
    (t.tensor p F).Bounded := by
  induction t with
  | leaf a => exact h a
  | pair _ _ hl hr => rw [tensor]; exact hl.tensor _ hr

variable {F : ∀ a, Score (p a).Cut} {u : ∀ a, (p a).Cut}

theorem nonpos (hF : ∀ a, F a ≤ .constant 0) (t : Tree I) :
    t.tensor p F ≤ .constant 0 := by
  induction t with
  | leaf a => exact hF a
  | pair l r hl hr =>
    rw [tensor]
    simpa using (pairOp p l r).tensor_mono hl hr

theorem nonneg (hF : ∀ a, Score.constant 0 ≤ F a) (t : Tree I) :
    Score.constant 0 ≤ t.tensor p F := by
  induction t with
  | leaf a => exact hF a
  | pair l r hl hr =>
    rw [tensor]
    simpa using (pairOp p l r).tensor_mono hl hr

theorem le_rect (hF : ∀ a, F a ≤ .constant 0)
    {s : ℝ} (h : ∀ a, (F a).ge s ≤ u a) (t : Tree I) :
    (t.tensor p F).ge s ≤ t.rect p u := by
  induction t with
  | leaf a => exact h a
  | pair l r hl hr =>
    rw [tensor, rect]
    refine le_trans ?_ ((pairOp p l r).rect_mono hl hr)
    rw [IndepPair.rect]
    apply le_inf
    · simpa [IndepPair.tensor_constant_right] using
        (pairOp p l r).tensor_mono (le_refl (l.tensor p F)) (r.nonpos p hF) s
    · simpa [IndepPair.tensor_constant_left] using
        (pairOp p l r).tensor_mono (l.nonpos p hF) (le_refl (r.tensor p F)) s

theorem mask_le (hF : ∀ a, Score.constant 0 ≤ F a)
    {s : ℝ} (h : ∀ a, u a ≤ (F a).ge s) (t : Tree I) :
    t.mask p u ≤ (t.tensor p F).ge s := by
  induction t with
  | leaf a => exact h a
  | pair l r hl hr =>
    rw [mask, tensor]
    refine sup_le (((pairOp p l r).left_mono hl).trans ?_) (((pairOp p l r).right_mono hr).trans ?_)
    · simpa [IndepPair.tensor_constant_right] using
        (pairOp p l r).tensor_mono (le_refl (l.tensor p F)) (r.nonneg p hF) s
    · simpa [IndepPair.tensor_constant_left] using
        (pairOp p l r).tensor_mono (l.nonneg p hF) (le_refl (r.tensor p F)) s

theorem rect_le (F : ∀ a, Score (p a).Cut) (d : I → ℝ) (c : ℝ) (t : Tree I) :
    t.rect p (fun a => (F a).ge (c * d a)) ≤ (t.tensor p F).ge (c * t.total d) := by
  induction t with
  | leaf a => exact le_refl _
  | pair _ _ hl hr =>
    rw [rect, tensor, total, mul_add]
    exact le_trans (IndepPair.rect_mono _ hl hr) (IndepPair.rect_le_ge_tensor ..)

theorem le_mask (F : ∀ a, Score (p a).Cut) (d : I → ℝ) (c : ℝ) (t : Tree I) :
    (t.tensor p F).gt (c * t.total d) ≤ t.mask p (fun a => (F a).gt (c * d a)) := by
  induction t with
  | leaf a => exact le_refl _
  | pair l r hl hr =>
    rw [mask, tensor, total, mul_add, IndepPair.gt_tensor]
    refine iSup₂_le fun x y => iSup_le fun hxy => ?_
    rw [IndepPair.rect]
    rcases lt_or_ge (c * l.total d) x with hx | hx
    · exact inf_le_left.trans (((pairOp p l r).left_mono
        ((Score.ge_le_gt _ hx).trans hl)).trans le_sup_left)
    · exact inf_le_right.trans (((pairOp p l r).right_mono
        ((Score.ge_le_gt _ (by linarith)).trans hr)).trans le_sup_right)

open scoped RankMetric

variable {A : Type} {g : Filter A} {v : A → ∀ a, (p a).Cut}

theorem rect_lim (h : ∀ a, Tendsto (fun b => v b a) g (𝓝 (u a))) (t : Tree I) :
    Tendsto (fun b => t.rect p (v b)) g (𝓝 (t.rect p u)) := by
  induction t with
  | leaf a => exact h a
  | pair l r hl hr =>
    exact (((pairOp p l r).leftHom.continuous.tendsto _).comp hl).inf_nhds
      (((pairOp p l r).rightHom.continuous.tendsto _).comp hr)

theorem mask_lim (h : ∀ a, Tendsto (fun b => v b a) g (𝓝 (u a))) (t : Tree I) :
    Tendsto (fun b => t.mask p (v b)) g (𝓝 (t.mask p u)) := by
  induction t with
  | leaf a => exact h a
  | pair l r hl hr =>
    exact (((pairOp p l r).leftHom.continuous.tendsto _).comp hl).sup_nhds
      (((pairOp p l r).rightHom.continuous.tendsto _).comp hr)

end Tree

namespace Descender

variable [B.Independent] [B.Complete] [H.Independent] [H.Complete]
  (D : Descender i)
  {p : ∀ a, Span B (X a)} {p' : ∀ a, Span H (X a)}
  {q : ∀ b, Span B (Y b)} {q' : ∀ b, Span H (Y b)}
  (hp : ∀ a, Align i (p a) (p' a))
  (hq : ∀ b, Align i (q b) (q' b))
  {F : ∀ a, Score (p' a).Cut} {G : ∀ b, Score (q' b).Cut}

theorem lower_tree (hF : ∀ a, (F a).Bounded) (s : Tree I) :
    D.lower (s.aligns hp) (s.tensor p' F) =
      s.tensor p (fun a => D.lower (hp a) (F a)) := by
  induction s with
  | leaf _ => rfl
  | pair l r hl hr =>
    rw [Tree.tensor, Tree.tensor, ← hl, ← hr]
    exact D.tensor (l.aligns hp) (r.aligns hp) (l.bounded p' hF) (r.bounded p' hF)

theorem gain_tree {s : Tree I} {t : Tree J}
    (f : Arrow (s.cell p) (t.cell q))
    (hF : ∀ a, (F a).Bounded) (hG : ∀ b, (G b).Bounded)
    {d : ℝ}
    (h : (f.lift (s.aligns hp) (t.aligns hq)).Gain (s.tensor p' F) (t.tensor q' G) d) :
    f.Gain (s.tensor p (fun a => D.lower (hp a) (F a)))
      (t.tensor q (fun b => D.lower (hq b) (G b))) d := by
  rw [← D.lower_tree hp hF, ← D.lower_tree hq hG]
  exact D.gain (s.aligns hp) (t.aligns hq) f (s.bounded p' hF) (t.bounded q' hG) h

end Descender

end OAI.ArithmeticGeometry.Langlands.Viaduct.Trim
