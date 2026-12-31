module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Assembly.Basic

/-!
Literal vertical rails.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace World

open Assembly Oscillator Literal MeasureTheory Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]
variable {D : Stage p N κ} {w v : World D}
variable {x y : Raw p Ls} {l u d : ℝ}

/-- Compact rails from grade d at zero, in band (l,u). -/
structure Rails (w : World D) (x : Raw p Ls) (l u d : ℝ) : Prop where
  left : w.Left 0 x d l
  right : w.Right 0 x d u

namespace Rails

lemma compact (h : w.Rails x l u d) : w.Compact x :=
  ⟨0,d,l,u,h.left,h.right⟩

lemma live (h : w.Rails x l u d) (t) : w.Live t x :=
  h.compact.live t

lemma val (h : w.Rails x l u d) : w.Val 0 x d :=
  h.right.val

lemma baseline (h : w.Rails x l u d) (a) : w.Secured a x (vert 0 d) :=
  h.val.secured a

lemma ray_left (h : w.Rails x l u d) (a) : w.Ray a x (vert (-1) l) :=
  h.left.ray a

lemma ray_right (h : w.Rails x l u d) (a) : w.Ray a x (vert 1 (-u)) :=
  h.right.ray a

lemma high (h : w.Rails x l u d) (hout : 0 < l ∨ u < 0) (a) (b : ℝ) :
    ∃ k, w.Secured a x k ∧ b < k.2 := by
  obtain ⟨f,hf,hpos⟩ : ∃ f, w.Ray a x f ∧ 0 < f.2 := by
    rcases hout with hl|hu
    · exact ⟨_,h.ray_left _,hl⟩
    · exact ⟨_,h.ray_right _,neg_pos.mpr hu⟩
  obtain ⟨g,hg⟩ := hf
  obtain ⟨r,hr⟩ := exists_gt (max 0 ((b-g.2)/f.2))
  rw [max_lt_iff,div_lt_iff₀ hpos] at hr
  refine ⟨_,hg r hr.1.le,?_⟩
  change b < g.2 + r*f.2
  linarith [hr.2]

variable [BaseLaw D.rawData]

lemma extend (h : w.Rails x l u d) (hs : w ≤ v) : v.Rails x l u d :=
  ⟨h.left.extend hs,h.right.extend hs⟩

lemma mono {l' u' d'} (h : w.Rails x l u d) (hl : l' ≤ l) (hu : u ≤ u') (hd : d' ≤ d) :
    w.Rails x l' u' d' :=
  ⟨h.left.mono hd hl,h.right.mono hd hu⟩

lemma add (h : w.Rails x l u d) (k : w.Rails y l u d) : w.Rails (x+y) l u d :=
  ⟨h.left.add k.left,h.right.add k.right⟩

lemma sub (h : w.Rails x l u d) (k : w.Rails y l u d) : w.Rails (x-y) l u d :=
  ⟨h.left.sub k.left,h.right.sub k.right⟩

end Rails

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
