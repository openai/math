module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Connection
import OAI.NumberTheory.Langlands.Tensor.Format.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.LawBasic
import OAI.NumberTheory.Langlands.Tensor.Calc
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Costs for settlement

Some general trial pricing rules: sums in a background, padding
with identity wires, and selecting an entry block against a tag.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open Analysis.Langlands CategoryTheory.Langlands

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Tensor
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {g : C → Prop} {H : Type} [Zero H] (p : Scene C H g)
variable {A B X Y : Ports C} {w : Finset (H × ℝ)} {I J L : Type}
  {F : Format (H × ℝ) I} {s : I → ℝ}

omit [Tensor C] in
lemma ports_pair (a : A.On w) (b : B.On w) : (A ⊗ₚ B).On w := by
  rintro (i | i)
  · exact a i
  · exact b i

variable [Finite I] [Finite L]

lemma bill_sum [Fintype J] (x : Trial H g L) {f}
    {e : J → L → I → Mor A.obj B.obj}
    (h : Legal g A B F s f) (k : ∀ j : J, Legal g A B F s (e j))
    (eq : ∀ l i, f l i = ∑ j, e j l i)
    (a : A.On w) (b : B.On w) (c : F.On w)
    (a' : x.A.On w) (b' : x.B.On w) (c' : x.F.On w)
    {P : ℝ} (bound : ∀ j, (p.token A B F s (e j) * p.ofTrial x).price ≤ P) :
    (p.token A B F s f * p.ofTrial x).price ≤
      ((P + p.width w * Real.log (Nat.card J) : ℝ) : EReal) := by
  rw [p.price_token_bg h, ← wExtend_coe, wExtend_le, WithBot.coe_add]
  simp_rw [eq, sum_tMap, ← finsum_eq_sum_of_fintype, flip_finsum (I := L) (J := J)]
  have r := h.tensor x.legal
  refine (p.law.sum_le _ w r.source r.target r.scores
    (fun j => ((k j).tensor x.legal).total.runs) (ports_pair a a') (ports_pair b b') (c.prod c')).trans
    (soft_le (p.law.width_nonneg _) fun j => ?_)
  simpa only [p.price_token_bg (k j), ← wExtend_coe, wExtend_le] using bound j

omit [Finite L] in
lemma runnable_id (h : A.Good g) : Runnable g A A (fun _ : L => aid _) :=
  ⟨h, h, fun _ => .id _⟩

lemma arrow_const {f} (h : Runnable g A B (fun _ : Unit => f)) :
    p.arrow A B (fun _ : L => f) = Probe.scalar (wExtend (p.cost A B f)) := by
  rw [← p.pull_arrow h (fun _ : L => ()), Probe.pull_const, p.point_arrow h]

lemma arrow_id (h : A.Good g) : p.arrow A A (fun _ : L => aid _) ≤ 1 := by
  induction A using Ports.induction with
  | one => exact p.arrow_one.le
  | leaf a t c =>
    rw [arrow_const p (runnable_id h), ← Probe.scalar_zero]
    apply Probe.scalar_mono
    rw [← wExtend_zero, wExtend_le]
    unfold Price.cost
    rw [Subsingleton.elim (Format.triv (α := Unit)) (.single (0, t)),
      p.law.instant _ _ h h .leaf .leaf]
    apply ciSup_le
    intro _
    simpa using p.law.size_id (h ()) c
  | pair a b i j =>
    have := mul_le_mul' (i h.left) (j h.right)
    rw [← p.arrow_tensor (runnable_id h.left) (runnable_id h.right)] at this
    simpa using this

/-- Compose on a first port-group. -/
lemma compose_left {f e} (h : Legal (L := L) g A (X ⊗ₚ B) F s f)
    (k : Runnable g X Y e) :
    let r := fun l i => f l i ≫ₐ (e l ⊗ₐ aid B.obj)
    Legal g A (Y ⊗ₚ B) F s r ∧
      p.token A (Y ⊗ₚ B) F s r ≤ p.token A (X ⊗ₚ B) F s f * p.arrow X Y e := by
  have b := h.target.right
  have k' := k.tensor (runnable_id b)
  refine ⟨⟨h.source, k'.target, h.scores, fun l i => .seq (h.runs l i) (k'.runs l)⟩,
    (p.token_arrow_seq h k').trans ?_⟩
  rw [p.arrow_tensor k (runnable_id b)]
  gcongr
  simpa using mul_le_mul_right (arrow_id p b) (p.arrow X Y e)

omit [Finite L] [Finite I] [Zero H] in
lemma legal_left {f e} (k : Runnable g X Y e) (h : Legal (L := L) g A B F s f) :
    Legal g (X ⊗ₚ A) (Y ⊗ₚ B) F s (fun l i => e l ⊗ₐ f l i) :=
  ⟨k.source.pair h.source, k.target.pair h.target, h.scores,
    fun l i => .tensor (k.runs l) (h.runs l i)⟩

variable {x : H × ℝ}

omit [Finite L] [Finite I] [Zero H] in
lemma legal_spot {f} (h : Legal g A B F s f) (b : L → J) (t : J → ℝ) :
    Legal g A B (F.prod (.single x)) (fun k => s k.1 + t k.2)
      (fun l k => spot (b l) (f l k.1) k.2) := by
  classical
  refine ⟨h.source, h.target, h.scores.prod (.single ..), fun l i => ?_⟩
  rw [spot_def]
  split
  · exact h.runs ..
  · exact .zero ..

lemma select [Finite J] (hs : F.LocalSum s) (u v : J → ℝ) (b : L → J) (c : ℝ)
    {f} (h : Legal g A B (F.prod (.single x)) (fun i => s i.1 + (u i.2 - v i.2 - c)) f) :
    let r := fun l i => spot (b l) (f l i) i.2
    Legal g A B (F.prod (.single x)) (fun i => s i.1 + u i.2) r ∧
      p.token A B (F.prod (.single x)) (fun i => s i.1 + u i.2) r ≤
        (p.token A B (F.prod (.single x)) (fun i => s i.1 + (u i.2 - v i.2 - c)) f *
          p.score x b v).shift c := by
  classical
  refine ⟨⟨h.source, h.target, hs.prod (.single ..), fun l i => ?_⟩, ?_⟩
  · rw [spot_def]
    split
    · exact h.runs ..
    · exact .zero ..
  rw [Scene.score, p.token_tag h (.single ..)]
  let drop (k : (I × J) × J) := if k.1.2 = k.2 then some k.1 else none
  have copy (k : (I × J) × J) (i : I × J) :
      drop k = some i ↔ k = (i, i.2) := by
    rcases k with ⟨a, j⟩
    simp [drop]
    grind
  have eq :
      (fun l i => spot (b l) (f l i) i.2) =
        (fun l => eraseSum drop (fun k => spot (b l) (f l k.1) k.2)) :=
    funext fun l => funext fun i =>
      (eraseSum_eq_single (f := (fun k => spot (b l) (f l k.1) k.2)) (i, i.2) ((copy _ _).mpr rfl)
        fun _ hd ne => (ne ((copy _ _).mp hd)).elim).symm
  rw [eq]
  refine p.token_erase_cost (legal_spot (x := x) h b v) drop ⟨?_, ?_⟩
    (hs.prod (.single ..)) c ?_
  · intro k _ hn
    refine ⟨x, fun l _ he => ?_⟩
    simp at he
    simpa [drop, he.1.2, he.2] using hn
  · simp only [copy]
    rintro _ _ _ _ _ _ rfl rfl _ hh
    exact hh.1
  · simp only [copy]
    rintro _ _ _ _ rfl
    linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template
