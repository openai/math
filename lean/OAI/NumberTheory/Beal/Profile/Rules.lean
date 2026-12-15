module
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.ScaledModel.Val

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

class WindowLaws : Prop where
  win_const {I S a} : Z.win I S a (fun _ => a) = Probe.tap (up a)

  win_mono_ae {I S a b f g} (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
      Z.win I S a f ≤ Z.win I S b g

  win_sup {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r))

  win_inf {I S a f g} (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊓ Z.win I S a g = Z.win I S a (fun r => min (f r) (g r))

  win_raise {I S a b f} (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r))

  win_res {I J : Sector} {S a f} (hf : Radial a f) (h : J ≤ I) :
    (Z.win I S a f).res J = Z.win J S a f

  win_shift {I S a f} (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t)

  win_len_sub {I : Sector} {S : Shape} {a f g} (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
      (Z.win I S a f).len - (Z.win I S a g).len =
        Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar)

  win_cap_μ {I S a f} (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂(Z.lab j.1).μShape I S (Z.b j.1))

  win_hinge {I S a b} {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i))

  win_pull_scale {I S a f} (hf : Radial a f) {c d} (hc : Z.Val c d) :
    (Z.win I S a f).pull (up a) (fun j => S.scale (c j)) =
      Z.win I S a (fun r => max a (f r - d / r))

  win_pull_unary_le {I S T m n a f} (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
      (Z.win I T a f).pull (up a) (fun _ => g.f) ≤
        Z.win I S a (fun r => f ((n : ℝ) / m * r))

  win_pull_unary {I S T m n a f} (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
      (Z.win I T a f).pull (up a) (fun _ => g.f) =
        Z.win I S a (fun r => f ((n : ℝ) / m * r))

  /-- Plugging a constant coefficient (may vary with the index) into a bilinear operation. -/
  win_pull_bilin_le {I S T V a f} (hf : Radial a f) (g : Shape.Bilin S T V)
    (c : ∀ j, S.X (Z.R j)) :
      (Z.win I V a f).pull (up a) (fun j => g.f (c j)) ≤ Z.win I T a f

  /-- Profile product rule. -/
  has_view_bilin_mixed {I J : Sector} {c : Cut} {S T V : Shape} {u v' a f g h}
    (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h) (hu : a ≤ u) (hv : a ≤ v')
    (hI : I ≤ c.I) (hJ : J ≤ c.I) (he : EnergyLe I J c.J f g h)
    (β : Shape.Bilin S T V) {W : World Z.series}
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
      W.Has (Z.view c V a h) (fun j ω => β.f (x j ω) (y j ω))

  has_win_frob {I a f} (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val)
    (q : ℕ) (hq : ∃ n : ℕ, q = v.resPrime.val ^ n)
    {W : World Z.series} {x : W.Val Z.R}
    (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
      W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q)

  /-- Reading one logarithmic period taps residue labels. -/
  at_of_win {F : Type} [Finite F] [Nonempty F]
    {I : Sector} {s : Set ℝ} {q : ℕ}
    (hs : IsBand s) (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s)
    (l : Z.I → F → Z.B)
    (hl : ∀ᶠ i in Z.u,
      (∀ x, l i x ∈ (Z.lab i).O) ∧
      (∀ x, (Z.lab i).av (l i x ^ q - l i x) < 1) ∧
      (∀ x y, x ≠ y → (Z.lab i).av (l i x - l i y) = 1))
    {W : World Z.series} {x : W.Val (fun _ => F)} {t : ℝ}
    (hx : W.Has (Z.win I .id 0 (rise 0 t s))
      (fun j ω => Z.red j (l j.1 (x j ω)))) :
      W.At (up t) x

  /-- Joint price convexity through pointwise profile interpolation. -/
  interp_view {c : Cut} {S : Shape} {a b m f g h} {t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (ht : t ∈ Set.Icc 0 1)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed c.I (x j)) :
      Read.Interp t ((Z.view c S a f).read x : Read Z.series A)
        ((Z.view c S b g).read x) ((Z.view c S m h).read x)

export WindowLaws (win_const win_mono_ae win_sup win_inf win_raise win_res win_shift win_len_sub
  win_cap_μ win_hinge
  win_pull_scale win_pull_unary_le win_pull_unary win_pull_bilin_le
  has_view_bilin_mixed has_win_frob at_of_win interp_view)

end OAI.NumberTheory.Beal.ScaledModel

namespace OAI.NumberTheory.Beal

/-- Profile laws. -/
class Profiles : Prop where
  laws {K : Type} [Field K] [NumberField K] {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) : Z.WindowLaws

attribute [instance] Profiles.laws

end OAI.NumberTheory.Beal
