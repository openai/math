module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Hot
public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Lens
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.PlacesAction

/-!
# Estimates for the Arch-ID argument

Theorem interface. Thin tests are filters of lenses in the arithmetic.
A `Wick` is the marker input with rank rules. At finite places we can
get zero beam (reduced slot image) on these tests. The main estimate says
that this implies *small* beam at archimedean places.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Filter _root_.NumberField

def dot (F : LField) (v : Place F) (d : ℝ) : Pin := d • Pin.stud F v

lemma dot_nn {F : LField} {v : Place F} {d : ℝ} (hd : 0 ≤ d) : 0 ≤ dot F v d :=
  smul_nonneg hd (Pin.stud_nonneg _ _)

lemma dot_through (F : LField) (v : Place F) (d : ℝ) : (dot F v d).Through F :=
  (Pin.through_stud ..).smul _

lemma dot_width (F : LField) (v : Place F) (d : ℝ) :
    Pin.width (dot F v d) = v.weight*d := by simp [dot,Pin.width_stud,mul_comm]

lemma mark_nn {F : GField} {v : InfinitePlace F} {s δ : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ δ) :
    0 ≤ markHot v s δ :=
  add_nonneg (dot_nn hs) (smul_nonneg hd Pin.H_nonneg)

variable {B : Base} {T : B.R.Bundle}

structure Tests
    (w : ℝ) (χ : Pin → T.Cut) (anchor : T.Cut → ℝ → Prop)
    (r : ℝ) (f : Filter (Lens T)) : Prop where
  wick : Wick w χ T.Clear anchor
  r_pos : 0 < r
  positive : ∀ᶠ l in f, 0 < l.S.rank
  small (a : ℝ) : 0 < a → ∀ᶠ l in f, l.S.rank < a
  cheap (a : ℝ) : r*w < a → ∀ᶠ l in f, l.S.deg ≤ a*l.S.rank
  anchor : ∀ᶠ l in f, anchor l.K l.S.rank

def Cold (χ : Pin → T.Cut) (r : ℝ) (f : Filter (Lens T)) (F : GField) (σ : F.G) : Prop :=
  ∀ (z : FinPlace F) (d D : ℝ), 0 < D → D < r*d →
    ∀ᶠ l in f, l.beam (B.place F (σ • z.toPlace)) D (χ (dot F z.toPlace d)) = ⊥

def Dim (f : Filter (Lens T)) (v : B.R.Place) (s : ℝ) (X : T.Cut) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ l in f, rk (l.beam v s X) ≤ a*l.S.rank

/-- Key theorem interface per base; for designated arch places. -/
def Estimates (B : Base) : Prop :=
  ∀ {T : B.R.Bundle} {w : ℝ} {χ : Pin → T.Cut} {anchor : T.Cut → ℝ → Prop}
    {r : ℝ} {f : Filter (Lens T)} {F : GField} {σ : F.G},
    Tests w χ anchor r f → Cold χ r f F σ →
    ∀ (v : InfinitePlace F) (s δ : ℝ), 0 < s → 0 < δ →
      Place.weight (.infinite v)*s + δ < w →
      Dim f (B.place F (σ • Place.infinite v)) (r*s) (χ (markHot v s δ))

variable {w r : ℝ} {χ : Pin → T.Cut} {anchor : T.Cut → ℝ → Prop} {f : Filter (Lens T)}

lemma Wick.anti (h : Wick w χ T.Clear anchor) {p q : Pin} (hp : 0 ≤ p) (le : p ≤ q) :
    χ q ≤ χ p := by
  rw [←sup_eq_right.mpr le,h.sup _ _ hp (hp.trans le)]
  exact inf_le_left

lemma Tests.gap (h : Tests w χ anchor r f) {p : Pin} (hp : 0 ≤ p) (lt : Pin.width p < w) :
    ∀ᶠ l in f, gap (χ p) l.K = l.S.rank := by
  filter_upwards [h.anchor,h.small _ (sub_pos.mpr lt),h.positive] with l a b c
  exact h.wick.gap p hp _ _ c b.le a

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
