module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Stage.Join
public import OAI.NumberTheory.Langlands.BlochKato.TP.MPoly.Poly
public import OAI.NumberTheory.Langlands.GField

/-!
# Literal marker words

Raw = ultrapower of marker polynomials at a (usually free) ultrafilter.
Words are *additive* subgroups, no scalar closure required. Stage price
with scale (n!)^(card μ + 1). Basic rate calculus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open Filter MPoly Stage
open MvPolynomial (C X mem_support_iff)

variable {μ : Type} {u : Ultrafilter ℕ}

abbrev Raw (μ : Type) (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) (Poly μ)
abbrev Word (μ : Type) (u : Ultrafilter ℕ) := AddSubgroup (Raw μ u)

/-- Representative of a literal. -/
def film (x : Raw μ u) : ℕ → Poly μ := Quotient.out x

lemma film_ok (x : Raw μ u) : (↑(film x) : Raw μ u) = x :=
  Quotient.out_eq x

lemma raw_ne {x : ℕ → Poly μ} : (↑x : Raw μ u) ≠ 0 ↔ ∀ᶠ n in u, x n ≠ 0 :=
  (not_congr (Germ.coe_eq (g := 0))).trans Ultrafilter.eventually_not.symm

instance : IsDomain (Raw μ u) := by
  have : NoZeroDivisors (Raw μ u) := by
    constructor
    intro x y
    refine Germ.inductionOn₂ x y ?_
    intro x y
    contrapose!
    rintro ⟨hx, hy⟩
    refine raw_ne (x := x * y) |>.2 ?_
    filter_upwards [raw_ne.1 hx, raw_ne.1 hy] with n hx hy using mul_ne_zero hx hy
  exact NoZeroDivisors.to_isDomain _

def Tame (X : Word μ u) : Prop := Nested (ground X)

def Fits (X : Word μ u) : Prop := SmallEnough (Nat.card μ) (ground X)

/-- Scale (n!)^(#μ+1), **not** divided by number field degree. -/
def Rate (X : Word μ u) : ℝ := price (Nat.card μ) (ground X)

/-- Divide by field degree. -/
def rate (F : GField) (X : Word μ u) : ℝ := Rate X / F.d

def gapW (F : GField) (X Y : Word μ u) : ℝ :=
  rate F X - rate F (X ⊓ Y)

def distW (F : GField) (X Y : Word μ u) : ℝ :=
  gapW F X Y + gapW F Y X

structure Legal (X : Word μ u) : Prop where
  tame : Tame X
  fits : Fits X

variable {X Y : Word μ u}

lemma tame_top : Tame (⊤ : Word μ u) := nested_univ
lemma tame_bot : Tame (⊥ : Word μ u) := nested_singleton 0
lemma Tame.inf (hx : Tame X) (hy : Tame Y) : Tame (X ⊓ Y) := Nested.inter hx hy
lemma Tame.sup (hu : (u : Filter ℕ) ≤ atTop)
    (hx : Tame X) (hy : Tame Y) : Tame (X ⊔ Y) := Nested.join hu hx hy

lemma fits_bot : Fits (⊥ : Word μ u) := (ticket_singleton _ 0).small
lemma Fits.mono (hy : Fits Y) (h : X ≤ Y) : Fits X := SmallEnough.sub hy h
lemma Fits.sup (hx : Fits X) (hy : Fits Y) : Fits (X ⊔ Y) := SmallEnough.join hx hy

lemma legal_bot : Legal (⊥ : Word μ u) := ⟨tame_bot, fits_bot⟩
lemma Legal.inf (hx : Legal X) (hy : Legal Y) : Legal (X ⊓ Y) :=
  ⟨hx.tame.inf hy.tame, hx.fits.mono inf_le_left⟩
lemma Legal.sup (hu : (u : Filter ℕ) ≤ atTop)
    (hx : Legal X) (hy : Legal Y) : Legal (X ⊔ Y) :=
  ⟨hx.tame.sup hu hy.tame, hx.fits.sup hy.fits⟩

lemma Rate_mono (hy : Fits Y) (h : X ≤ Y) : Rate X ≤ Rate Y := price_mono hy h
lemma Rate_nonneg (hx : Fits X) : 0 ≤ Rate X := price_nonneg hx
lemma Rate_bot : Rate (⊥ : Word μ u) = 0 :=
  le_antisymm (ticket_singleton _ _).price_le (Rate_nonneg fits_bot)
lemma Rate_modular (hu : (u : Filter ℕ) ≤ atTop)
    (hx : Legal X) (hy : Legal Y) :
    Rate (X ⊓ Y) + Rate (X ⊔ Y) = Rate X + Rate Y :=
  price_modular hu hx.tame hy.tame hx.fits hy.fits

lemma ground_iInf {ι : Sort*} (A : ι → Word μ u) : ground (⨅ i, A i) = ⋂ i, ground (A i) :=
  AddSubgroup.coe_iInf

lemma tame_iInf_nat {A : ℕ → Word μ u} (h : ∀ i, Tame (A i)) : Tame (⨅ i, A i) := by
  rw [Tame, ground_iInf]
  exact nested_iInter h

lemma legal_iInf_nat {A : ℕ → Word μ u} (h : ∀ i, Legal (A i)) : Legal (⨅ i, A i) :=
  ⟨tame_iInf_nat fun i => (h i).tame, (h 0).fits.mono (iInf_le _ _)⟩

lemma Rate_iInf (hu : (u : Filter ℕ) ≤ atTop)
    {A : ℕ → Word μ u} (ha : Antitone A) (h : ∀ i, Legal (A i)) :
    Tendsto (fun i => Rate (A i)) atTop (nhds (Rate (⨅ i, A i))) := by
  simp only [Rate, ground_iInf]
  exact tendsto_price_iInter hu (fun _ _ hi => ha hi)
    (fun i => (h i).tame) (fun i => (h i).fits)

variable (F : GField)

lemma rate_mono (hy : Fits Y) (h : X ≤ Y) : rate F X ≤ rate F Y :=
  div_le_div_of_nonneg_right (Rate_mono hy h) (Nat.cast_nonneg _)
lemma rate_nonneg (hx : Fits X) : 0 ≤ rate F X :=
  div_nonneg (Rate_nonneg hx) (Nat.cast_nonneg _)
lemma rate_bot : rate F (⊥ : Word μ u) = 0 := by rw [rate, Rate_bot, zero_div]

lemma rate_modular (hu : (u : Filter ℕ) ≤ atTop)
    (hx : Legal X) (hy : Legal Y) :
    rate F (X ⊓ Y) + rate F (X ⊔ Y) = rate F X + rate F Y := by
  unfold rate
  rw [← add_div, ← add_div, Rate_modular hu hx hy]

lemma rate_iInf (hu : (u : Filter ℕ) ≤ atTop)
    {A : ℕ → Word μ u} (ha : Antitone A) (h : ∀ i, Legal (A i)) :
    Tendsto (fun i => rate F (A i)) atTop (nhds (rate F (⨅ i, A i))) :=
  (Rate_iInf hu ha h).div_const _

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
