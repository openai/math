module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Expr
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away

/-!
# Null rules
Paper 2, fc:fm:statement.

Pullback will be admissible. Locality need only be listed for positive finite free
covers: Zariski locality follows from the smallness rule (approximate by zero).
For some auxiliary statements we toggle positive finite free locality off.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open CategoryTheory Sites

variable {k : Type} [Field k] {R S : CommAlgCat.{0} k}
variable {d : Deco R} {d' : Deco S} {f : R ⟶ S}

theorem Deco.Hom.away (hf : d.Hom d' f) (x : R) :
    (d.push (toAway R x)).Hom (d'.push (toAway S (f x))) (awayMap f x) :=
  Hom.of_comp (by rw [toAway_awayMap]; exact hf.comp (d'.hom_push _))

variable [Points k]

/-- Restrict an expression. -/
def Expr.restrict (e : Expr d) (x : R) : Expr (d.push (toAway R x)) :=
  Expr.map (d.hom_push _) e

theorem Expr.restrict_map (hf : d.Hom d' f) (e : Expr d) (x : R) :
    restrict (map hf e) (f x) = map (hf.away x) (restrict e x) := by
  rw [restrict, restrict, ← map_comp, ← map_comp]
  congr 2
  exact (toAway_awayMap f x).symm

/-- A row of small data. -/
structure Page (d : Deco R) (b : Budget R) (N : ℕ) (t : ℝ) where
  ι : Type
  [finite : Finite ι]
  card : Nat.card ι ≤ N
  x : ι → R
  span : Ideal.span (Set.range x) = ⊤
  e : (i : ι) → Expr (d.push (toAway R (x i)))
  tiny (i) : b.Tiny (toAway R (x i)) N (e i) t

attribute [instance] Page.finite

/-- Pullback of a page. -/
def Page.map {b : Budget R} {N : ℕ} {t : ℝ} (p : Page d b N t) (hf : d.Hom d' f) :
    Page d' (b.map f) N t where
  ι := p.ι
  card := p.card
  x := f.hom ∘ p.x
  span := Trop.span_range f.hom p.x p.span
  e i := Expr.map (hf.away (p.x i)) (p.e i)
  tiny i := (p.tiny i).map (toAway_awayMap _ _) _

/-- Standard sequence of tolerances. -/
def tol (n : ℕ) : ℝ := (n + 1 : ℝ)⁻¹

/--
Nullity with optional finite free locality. All rules are vertical.
In the smallness rule we take fixed prescribed tolerances (one may
always take a subsequence).
-/
inductive NullRel (ff : Prop) : {R : CommAlgCat.{0} k} → (d : Deco R) → Expr d → Prop where
  | zero {R : CommAlgCat k} (d : Deco R) : NullRel ff d 0
  | add {R : CommAlgCat k} {d : Deco R} {x y} :
      NullRel ff d x → NullRel ff d y → NullRel ff d (x + y)
  | smul {R : CommAlgCat k} {d : Deco R} (a : Reals R) {x} :
      NullRel ff d x → NullRel ff d (a • x)
  | free {R S : CommAlgCat k} {d : Deco R} {f : R ⟶ S} {x} (hf : PositiveFree f.op) (h : ff) :
      NullRel ff (d.push f) (Expr.map (d.hom_push _) x) → NullRel ff d x
  | approx {R : CommAlgCat k} {d : Deco R} {b : Budget R} {N : ℕ} {x : Expr d}
      (h : b.Valid d) (p : (n : ℕ) → Page d b N (tol n))
      (h' : ∀ n i, NullRel ff _ (x.restrict ((p n).x i) - (p n).e i)) :
      NullRel ff d x

/-- Nullity. -/
abbrev Null (d : Deco R) := NullRel True d

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms
